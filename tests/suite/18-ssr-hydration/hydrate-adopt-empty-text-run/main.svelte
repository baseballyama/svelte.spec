<script>
	let a = $state('');
	let b = $state('');
	let c = $state('');
</script>

<div>{a}{b}<code>{c}</code></div>
<button onclick={() => { a = 'A'; b = 'B'; c = 'C'; }}>go</button>
