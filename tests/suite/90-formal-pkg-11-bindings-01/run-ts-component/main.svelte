<script lang="ts">
	import Child from './Child.svelte';
	let value: string | undefined = $state('v');
	let text: any = $state('t');
	let key = $state('a');
	let obj: any = $state({ a: 'oa', b: { c: 'obc' }, 'd e': 'ode', value: 'ov' });
</script>

<Child bind:value={value!} />
<Child bind:value={value as string} />
<Child bind:value={<string>value} />
<Child bind:value={value satisfies string | undefined} />
<Child bind:value={obj.a as string} />
<Child bind:value={obj!.a} />
<Child bind:value={(obj as any).a} />
<Child bind:value={(<any>obj).b.c!} />
<Child bind:value={((obj! as any).b satisfies any).c as string} />
<Child bind:value={obj[key as string]} />
<Child bind:value={obj['d e' as string]} />
<input bind:value={value} />
<input bind:value={text} />
<input bind:value={obj.a} />
<input bind:value={obj.b.c} />
<input bind:value={obj['d e']} />
<input bind:value={obj.value} />
