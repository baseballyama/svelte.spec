<script lang="ts">
	let value: string | undefined = $state('v');
	let text: any = $state('t');
	let key = $state('a');
	let obj: any = $state({ a: 'oa', b: { c: 'obc' }, 'd e': 'ode', value: 'ov' });
</script>

<input bind:value="{value!}" />
<input bind:value|x={obj.a!} />
<input bind:value|x|y = "{ (obj as any).b.c }" />
<input bind:value={(value!)} />
<input bind:value={(value as any)!} />
<input bind:value={((text))} />
<input bind:value={value!!} />
<input bind:value />
<input bind:value={value} />
<input bind:value={text} />
<input bind:value={obj.a} />
<input bind:value={obj.b.c} />
<input bind:value={obj['d e']} />
<input bind:value={obj.value} />
