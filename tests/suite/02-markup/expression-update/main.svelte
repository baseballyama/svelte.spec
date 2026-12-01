<script>
	let n = $state(1);
	let v = $state('x');
</script>

<button onclick={() => { n++; v = null; }}>go</button>
<p>a {n} b {v} c</p>
