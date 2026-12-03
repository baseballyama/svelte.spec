<script>
	let value = $state('v');
	let checked = $state(true);
</script>

<button onclick={() => { value = undefined; checked = undefined; }}>clear</button>
<button onclick={() => { value = 'w'; checked = true; }}>set</button>
<input {...{ value }} />
<input type="checkbox" {...{ checked }} />
<input {value} {...{}} />
<input type="checkbox" {checked} {...{}} />
<input defaultValue="d" {...{ value }} />
<input type="checkbox" defaultChecked {...{ checked }} />
<input defaultValue="e" {...{ value: undefined }} />
<input type="checkbox" defaultChecked {...{ checked: undefined }} />
