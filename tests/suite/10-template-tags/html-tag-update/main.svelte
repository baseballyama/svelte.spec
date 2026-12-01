<script>
	let value = $state('<b>a</b><i>b</i>');
	let tick = $state(0);
</script>

<button onclick={() => (value = '<u>c</u>')}>change</button>
<button onclick={() => (value = null)}>clear</button>
<button onclick={() => tick++}>same</button>
<p>x{@html tick >= 0 ? value : ''}y</p>
