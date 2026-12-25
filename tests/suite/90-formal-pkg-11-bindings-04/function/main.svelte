<script>
	import { getter, set } from './helpers.js';

	let yes = $state(true);
	const f0 = getter(0, ['a', 'second']);
	const f1 = getter(1, [true, false]);
	const f2 = getter(2, ['<i>', 'x']);
	const f3 = getter(3, ['b', 'a']);
	const f4 = getter(4, ['h', '']);
	const f5 = getter(5, ['']);
	const f6 = getter(6, ['', 'x']);
	const f7 = getter(7, [undefined, 'x']);
</script>

<input bind:value={f0, set} />
<input bind:value={f0, set} />
<input type="checkbox" bind:checked={f1, set} />
<textarea bind:value={f2, set}></textarea>
<select bind:value={f3, set}><option>a</option><option>b</option></select>
{#if yes}<details bind:open={f1, set}></details><p contenteditable="true" bind:innerHTML={f4, set}></p>{:else}{/if}
<p contenteditable="true" bind:textContent={f5, set}><input bind:value={f6, set} /></p>
<input bind:value={f7, set} />
