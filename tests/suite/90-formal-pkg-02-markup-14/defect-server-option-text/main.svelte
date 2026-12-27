<script>
	let a = $state('a & <b>');
	let ea = $state('a &amp; &lt;b>');
</script>

<select value={a}><option>a &amp; &lt;b> </option><option>x</option></select>
<select value={ea}><option>a &amp; &lt;b> </option><option>x</option></select>
