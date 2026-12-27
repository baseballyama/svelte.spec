<script>
	let u = $state(undefined);
	let no = $state({ id: 'i' });
</script>

<select><option value={u}>t</option><option>{u}</option></select>
<select {...no}><option value={u}>t</option></select>
