<script>
	import Child from './Child.svelte';
	import Writer from './Writer.svelte';
	let s = $state({ n: 0, show: 1, back: 0 });
	$effect.pre(() => {
		if (s.back) s.show = s.back;
	});
</script>

<button onclick={() => s.n++}>x</button>
<Writer {s} />
{#if s.show}<Child {s} />{/if}
