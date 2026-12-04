<script>
	import Child from './Child.svelte';

	const calls = (globalThis.__calls = []);
	const f = (globalThis.__f = { a: () => calls.push('a'), b: () => calls.push('b'), c: () => calls.push('c') });
	let second = $state(false);
	const props = $derived(second ? { onclick: f.a } : { onclick: f.a });
</script>

<button onclick={() => (second = true)}>change</button>
<Child {...props} label="go" />
