<script lang="ts">
	let element: HTMLElement | null = $state(null);
	let other: HTMLElement | null = $state(null);
	let with_state = $state({ foo: 1 });
	let binding: number | null = $state(2);
	let count = $state(1)!;
	let double = $derived(count! * 2) as number;
</script>

{count as number} {double!}
<div bind:this={element as HTMLElement}></div>
<div bind:this={other!}></div>
<input type="number" bind:value={(with_state as { foo: number }).foo} />
<input type="number" bind:value={binding!} />
<p>{element?.tagName} {other?.tagName}</p>
<output>{with_state.foo} {binding}</output>
