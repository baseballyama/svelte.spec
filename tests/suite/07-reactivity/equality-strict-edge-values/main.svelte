<script>
	let v = $state(null);
	$effect(() => {
		console.log('effect ' + typeof v + ' ' + String(v));
	});
</script>

<button onclick={() => (v = undefined)}>undefined</button>
<button onclick={() => (v = '1')}>string</button>
<button onclick={() => (v = 1)}>number</button>
<button onclick={() => (v = true)}>true</button>
