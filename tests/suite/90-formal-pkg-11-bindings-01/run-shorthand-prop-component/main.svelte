<script>
	import Child from './Child.svelte';
	let value = $state('v');
	let text = $state('t');
	let key = $state('a');
	let obj = $state({ a: 'oa', b: { c: 'obc' }, 'd e': 'ode', value: 'ov' });
</script>

<Child bind:text />
<Child bind:text={text} />
<Child bind:text|m />
<Child bind:value />
<input bind:value={value} />
<input bind:value={text} />
<input bind:value={obj.a} />
<input bind:value={obj.b.c} />
<input bind:value={obj['d e']} />
<input bind:value={obj.value} />
