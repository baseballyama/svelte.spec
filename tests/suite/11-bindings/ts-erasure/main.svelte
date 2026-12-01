<script lang="ts">
	let obj: { a: string } = $state({ a: 'x' });
	let value: string | undefined = $state('y');
	let any: any = $state({ b: 'z' });
</script>

<input bind:value={obj.a as string} />
<input bind:value={value!} />
<input bind:value={(any as { b: string }).b} />
<input bind:value={value satisfies string | undefined} />
<input bind:value={<string>obj.a} />
<output>{obj.a} {value} {any.b}</output>
