<script module>
	let shared = $state(0);
	console.log(shared);
	class M {}
	export function m() {
		class N {}
		return [new M(), new N()];
	}
</script>

<script>
	let { p, q = $bindable(), ...rest } = $props();
	let count = $state(0);
	let raw = $state.raw({});
	let object = $state({});
	let double = $derived(count * 2);
	let plain = 1;
	let other = 2;
	let hidden = 3;
	let element;

	console.log(count, count, raw, object, double, double, p, q, rest.a);
	console.log(() => count, $state.snapshot(double));
	$inspect(count);

	function f() {
		class A {}
		let local = $state(1);
		if (local) return new (class {})();
		return () => [new (class {})(), new A(), local];
	}

	function change() {
		count = 1;
		plain = 2;
		hidden = 2;
		f();
	}
	// svelte-ignore state_referenced_locally
	console.log(count, count);
</script>

<p bind:this={element}>{plain}{plain}{other}</p>
<button onclick={() => { change(); return hidden; }}>{count}{object}</button>
