import { untrack } from 'svelte';
export const a = $state({ n: 1 });
let b = $state.raw([1]), { c, d: [e = 2] } = $state({ c: 1, d: [] });
const twice = $derived(a.n * 2), sum = $derived.by(() => { let s = 0; for (const x of b) s += x; return s; });
export class Box {
	value = $state(0);
	#hidden = $state.raw();
	double = $derived(this.value * 2);
	late;
	constructor(v) {
		this.late = $state(v);
		this.other = $derived.by(() => this.late);
		$effect(() => { this.#hidden = untrack(() => this.value); });
	}
	static *all() { yield new Box(1); }
}
export function watch(f) {
	if (!$effect.tracking()) {
		return $effect.root(() => {
			$effect.pre(() => f(twice));
			$effect(() => {
				$inspect(sum, c).with(console.log);
				return () => {};
			});
		});
	}
}
export const copy = () => [$state.snapshot(a), $state.eager(c), $effect.pending(), e];
label: for (let i = 0; i < 2; i++) { try { b = [...b, i]; continue label; } catch { break; } finally { c += 1; } }
export default () => sum;
