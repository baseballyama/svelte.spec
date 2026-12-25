<script>
	let value = $state('v');
	let text = $state('t');
	let key = $state('a');
	let obj = $state({ a: 'oa', b: { c: 'obc' }, 'd e': 'ode', value: 'ov' });
</script>

<input bind:value|x={value} />
<input bind:value|x|y={obj.a} />
<input bind:value|once|trim|number="{obj.b.c}" />
<input bind:value|x />
<input bind:value|={text} />
<input bind:value||={value} />
<input bind:value|x|x={obj.value} />
<input bind:value|preventDefault = { obj['d e'] } />
<input bind:value={value} />
<input bind:value={text} />
<input bind:value={obj.a} />
<input bind:value={obj.b.c} />
<input bind:value={obj['d e']} />
<input bind:value={obj.value} />
