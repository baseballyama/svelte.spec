<script lang="ts">
	let value: string | undefined = $state('v');
	let text: any = $state('t');
	let key = $state('a');
	let obj: any = $state({ a: 'oa', b: { c: 'obc' }, 'd e': 'ode', value: 'ov' });
</script>

<input bind:value={value!} />
<input bind:value={value as string} />
<input bind:value={<string>value} />
<input bind:value={value satisfies string | undefined} />
<input bind:value={obj.a as string} />
<input bind:value={obj!.a} />
<input bind:value={(obj as any).a} />
<input bind:value={(<any>obj).b.c!} />
<input bind:value={((obj! as any).b satisfies any).c as string} />
<input bind:value={obj[key as string]} />
<input bind:value={obj['d e' as string]} />
<input bind:value={value} />
<input bind:value={text} />
<input bind:value={obj.a} />
<input bind:value={obj.b.c} />
<input bind:value={obj['d e']} />
<input bind:value={obj.value} />
