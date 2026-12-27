<script>
	import { log } from './helpers.js';
	import Options from './Options.svelte';

	let v = $state('<b>');
	let two = $state(2);
	let list = $state(['x', 'y']);
	let yes = $state(true);
	let r = $state(null);
</script>

<input bind:value={v} bind:this={r} /><input type="checkbox" bind:checked={yes} /><input type="checkbox" value="y" bind:group={list} /><input type="radio" value={2} bind:group={two} /><input type="radio" value={'2'} bind:group={two} /><input bind:value={() => log('get', v), (x) => (v = x)} /><div contenteditable bind:textContent={v}></div><div contenteditable bind:innerHTML={v}></div><video bind:paused={yes}></video><textarea value={log('value', '<x>\n')} title={log('title', 't')}></textarea><textarea bind:value={v}></textarea><textarea bind:value={() => log('area', v), (x) => (v = x)} title={log('area title', 't')}></textarea><div contenteditable bind:innerText={() => log('edit', v), (x) => (v = x)} title={log('edit title', 't')}></div><select value={two}><option value={'2'}>no</option>{#if yes}<Options></Options>{/if}</select><select bind:value={v}><option>a</option><option>{v}</option></select><select multiple value={list}>{#each ['w', 'x', 'y'] as o}<option>{o}</option>{/each}</select>
