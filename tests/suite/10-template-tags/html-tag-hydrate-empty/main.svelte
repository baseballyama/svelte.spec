<script>
	let markup = $state('');
</script>

<button onclick={() => (markup = '<b>x</b>')}>fill</button>
<div>{@html markup}</div>
<p>a{@html markup}z</p>
