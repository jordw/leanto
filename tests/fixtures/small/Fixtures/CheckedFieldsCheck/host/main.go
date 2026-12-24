package main

import (
	"fmt"

	"leanto.gen/rt"
	c "leanto.gen/tests/fixtures/small/fixtures/checkedfields"
)

func ns(ks ...uint64) []rt.Nat {
	out := []rt.Nat{}
	for _, k := range ks {
		out = append(out, rt.NatOf(k))
	}
	return out
}

func main() {
	fmt.Println(c.Total(c.Order{Items: ns(1000, 500), Notes: []string{"a"}}), c.Total(c.Order{}))
	fmt.Println(c.Size(c.ActionPay{Parts: ns(1, 2)}), c.Size(c.ActionLog{Codes: ns(3, 4)}), c.Size(c.ActionStop{}),
		c.Paid([]c.Action{c.ActionPay{Parts: ns(1, 2)}, c.ActionStop{}, c.ActionLog{Codes: ns(5)}}))
	grid := c.Grid{Cells: ns(1, 2, 3), At: rt.NatOf(4)}
	fmt.Println(c.Step(grid).At, c.Steps(grid, rt.NatOf(1000)).At, c.Sum(grid), c.Sum(c.Steps(grid, rt.NatOf(10))))
	add := c.EventAdd{Codes: ns(1, 2), More: ns(7)}
	fmt.Println(c.Weigh(add), c.Weigh(c.Next(add)), c.Weigh(c.Next(c.EventRows{Rows: [][]rt.Nat{ns(5, 6), ns()}})), c.Weigh(c.Next(c.EventGrid{G: grid})))
	fmt.Println(c.WeighAll([]c.Event{c.EventNone{}, c.EventGrid{G: grid}, c.EventRows{Rows: [][]rt.Nat{ns(), ns(1)}}, c.EventAdd{Codes: ns(9)}}))
	best := ns(1, 1)
	fmt.Println(c.Score(c.Board{Grids: []c.Grid{grid, c.Step(grid)}, Best: &best, Pair: rt.Pair[rt.Nat, []rt.Nat]{A: rt.NatOf(3), B: ns(8)}, Last: &grid}), c.Score(c.Board{}))
	fmt.Println(c.Count(c.Box[rt.Nat]{Value: rt.NatOf(1), Many: ns(2, 3)}), c.Letters(c.Box[string]{Value: "abc", Many: []string{"d"}}))
	fmt.Println(c.WeighCrate(c.CrateFull[rt.Nat]{Items: ns(1, 2), Label: "abc"}), c.WeighCrate(c.CrateLists[rt.Nat]{Rows: ns(4, 5)}), c.WeighCrate(c.CrateEmpty[rt.Nat]{}),
		c.Turn(c.Tray[rt.Nat]{Slots: ns(7, 8), Turn: rt.NatOf(1)}).Turn)
	fmt.Println(c.Weight(c.Flip(c.RopeNode{Left: c.RopeLeaf{Cells: ns(1, 2)}, Right: c.RopeLeaf{}})))
}
