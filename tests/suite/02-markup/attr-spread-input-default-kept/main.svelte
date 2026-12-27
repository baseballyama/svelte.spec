<script>
	let on = $state(false);
</script>

<button onclick={() => (on = true)}>add</button>
<input {...on ? { defaultValue: 'd', value: null } : { defaultValue: 'd' }} />
<input type="checkbox" {...on ? { defaultChecked: true, checked: null } : { defaultChecked: true }} />
