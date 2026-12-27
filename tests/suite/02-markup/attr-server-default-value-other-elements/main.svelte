<script>
	let { on = true, spread = { defaultValue: 'x', defaultChecked: true } } = $props();
</script>

<p {...spread}>t</p>
<select defaultValue="a" defaultChecked={on}><option>a</option></select>
<select value="a" defaultChecked={on}><option>a</option></select>
