<script>
	let { a, ...v } = $props();
	export function f() {
		return v;
	}
	const g = (p = v) => [p, () => v];
	const d = $derived(v), e = $derived.by(() => [v, d]);
	$effect(() => console.log(v, g, e));
</script>

<button title={String(v)} onclick={() => v}>{v}{#if v}{[v].length}{/if}</button>
