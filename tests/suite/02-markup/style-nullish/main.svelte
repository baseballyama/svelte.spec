<script>
	let s = $state('color: red');
</script>

<button onclick={() => (s = s === 'color: red' ? 'display: none' : null)}>go</button>
<div style={s}></div><span style={null}></span>
