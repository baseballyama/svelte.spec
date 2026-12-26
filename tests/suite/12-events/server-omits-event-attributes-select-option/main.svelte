<script>
	let value = $state('a');
	function make(name) {
		console.log('evaluated', name);
		return () => {};
	}
</script>

<select value="a" onchange={make('select value')}><option value="a" onclick={make('option')}>A</option></select>
<select bind:value onchange={make('select bind:value')} onping={make('ping')}><option>a</option></select>
<select {...{ title: 't' }} onchange={make('select spread')}><option {...{ title: 'o' }} onclick={make('option spread')}>a</option></select>
