<script>
	let raw = '<span><em>raw html!!!\\o/</span></em>';
	let i = 0;
	const values = ['', 'how about <strong>unclosed elements?'];
</script>

<button on:click={() => (raw = values[i++])}>next</button>
<p>before{@html raw}after</p>
