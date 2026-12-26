<script>
	import Child from './Child.svelte';
	import Pre from './Pre.svelte';
	import Writer from './Writer.svelte';
	let s = $state({ n: 0, show: 1 });
</script>

<button onclick={() => s.n++}>x</button>
<Writer {s} />
{#if s.show}<Child {s} />{/if}
<Pre {s} />
