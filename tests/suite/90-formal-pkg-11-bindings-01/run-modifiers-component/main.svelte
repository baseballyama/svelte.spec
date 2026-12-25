<script>
	import Child from './Child.svelte';
	let value = $state('v');
	let text = $state('t');
	let key = $state('a');
	let obj = $state({ a: 'oa', b: { c: 'obc' }, 'd e': 'ode', value: 'ov' });
</script>

<Child bind:value|x={value} />
<Child bind:value|x|y={obj.a} />
<Child bind:value|once|trim|number="{obj.b.c}" />
<Child bind:value|x />
<Child bind:value|={text} />
<Child bind:value||={value} />
<Child bind:value|x|x={obj.value} />
<Child bind:value|preventDefault = { obj['d e'] } />
<input bind:value={value} />
<input bind:value={text} />
<input bind:value={obj.a} />
<input bind:value={obj.b.c} />
<input bind:value={obj['d e']} />
<input bind:value={obj.value} />
