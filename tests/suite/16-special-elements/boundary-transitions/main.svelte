<script>
	let n = $state(0);
	let fails = true;
	function check(v) {
		if (v > 0 && fails) throw new Error('x');
		return v;
	}
	function fade(node) {
		return { duration: 100, css: (t) => `opacity: ${t}` };
	}
</script>

<svelte:boundary onerror={() => console.log('onerror, content present: ' + (document.querySelector('#content') !== null))}>
	<p id="content" out:fade>{check(n)}</p>
	{#snippet failed(e, reset)}
		<button
			id="reset"
			out:fade
			onclick={() => {
				fails = false;
				reset();
			}}>reset</button
		>
	{/snippet}
</svelte:boundary>
<button id="inc" onclick={() => n++}>inc</button>
