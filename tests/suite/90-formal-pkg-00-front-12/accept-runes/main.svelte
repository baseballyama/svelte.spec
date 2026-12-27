<script>
	let { a, b = $bindable(1), ...rest } = $props();
	const id = $props.id();
	let s = $state({ x: 1 });
	let r = $state.raw([]);
	const d = $derived(s.x + 1);
	const e = $derived.by(() => s.x);
	class C {
		#n = $state(0);
		m = $derived(this.#n);
		constructor() { this.z = $state(1); }
	}
	$effect.pre(() => { s.x; });
	$effect(() => { $inspect(s).with(() => {}); });
	export function f() { return [$state.snapshot(s), $effect.tracking(), new C(), r]; }
</script>

<p {id}>{a}{b}{d}{e}{rest.x}</p>
