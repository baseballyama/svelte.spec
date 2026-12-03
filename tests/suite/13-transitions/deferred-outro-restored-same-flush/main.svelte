<script>
	let visible = $state(true);
	let restore = $state(false);

	function send(node) {
		console.log('send');
		return () => {
			console.log('deferred');
			return { duration: 100, css: (t) => `opacity: ${t}` };
		};
	}

	$effect(() => {
		if (restore) visible = true;
	});
</script>

<button onclick={() => { visible = false; restore = true; }}>go</button>

{#if visible}
	<p out:send onoutroend={() => console.log('outroend')}>deferred outro</p>
{/if}
