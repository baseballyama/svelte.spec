<script>
	import Child from './Child.svelte';
	let value = $state('v');
	let text = $state('t');
	let key = $state('a');
	let obj = $state({ a: 'oa', b: { c: 'obc' }, 'd e': 'ode', value: 'ov' });
</script>

<Child bind:value={value} />
<Child bind:value ={obj.a} />
<Child bind:value= {obj.b.c} />
<Child bind:value = {text} />
<Child bind:value={ value } />
<Child bind:value
	=
	{
		obj.a
	} />
<Child bind:value	=	{	obj.b.c	} />
<Child bind:value = {　text﻿} />
<Child bind:value={obj .a} />
<input bind:value={value} />
<input bind:value={text} />
<input bind:value={obj.a} />
<input bind:value={obj.b.c} />
<input bind:value={obj['d e']} />
<input bind:value={obj.value} />
