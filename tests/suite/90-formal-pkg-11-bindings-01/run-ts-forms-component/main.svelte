<script lang="ts">
	import Child from './Child.svelte';
	let value: string | undefined = $state('v');
	let text: any = $state('t');
	let key = $state('a');
	let obj: any = $state({ a: 'oa', b: { c: 'obc' }, 'd e': 'ode', value: 'ov' });
</script>

<Child bind:value="{value!}" />
<Child bind:value|x={obj.a!} />
<Child bind:value|x|y = "{ (obj as any).b.c }" />
<Child bind:value={(value!)} />
<Child bind:value={(value as any)!} />
<Child bind:value={((text))} />
<Child bind:value={value!!} />
<Child bind:value />
<input bind:value={value} />
<input bind:value={text} />
<input bind:value={obj.a} />
<input bind:value={obj.b.c} />
<input bind:value={obj['d e']} />
<input bind:value={obj.value} />
