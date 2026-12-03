<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
	const onclick = f;
</script>

<svelte:head><meta aria-hidden="true"><link href="x" rel="icon" role="button"></svelte:head>
<svelte:boundary><img src="a"></svelte:boundary>
{#snippet s()}<img src="a">{/snippet}{@render s()}
{#each [1] as i}<img src="a">{:else}<img src="b">{/each}
{#await x}<img src="a">{:then y}<img src="b">{:catch e}<img src="c">{/await}
{#key x}<img src="a">{/key}
