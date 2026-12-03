<script>
	import A from './A.svelte';
	import B from './B.svelte';
	let n = $state(0);
	let m = $state(0);
</script>

<B {n} />
<A />
<svelte:head>
	{#each [1] as _}<title>E {m}</title>{/each}
	<title>Main</title>
</svelte:head>
<button onclick={() => n++}>n</button>
<button onclick={() => m++}>m</button>
