<script>
	let a = $state('A');
	let b = $state('B');
	let c = $state(0);
</script>

<svelte:head><title>{a}</title><title>{b}</title></svelte:head>
<output>{c}</output>
<button onclick={() => (a += '!')}>a</button>
<button onclick={() => c++}>c</button>
