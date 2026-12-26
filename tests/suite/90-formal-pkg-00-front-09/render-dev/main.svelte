<script>
	import { createRawSnippet, mount, unmount } from 'svelte';
	import { slide } from 'svelte/transition';
	import Empty from './Empty.svelte';

	const text = createRawSnippet(() => ({ render: () => ' x ' }));
	const two = createRawSnippet(() => ({ render: () => '<b></b><i></i>' }));
	const one = createRawSnippet(() => ({ render: () => ' <b></b> ' }));
	let br = $state('br');
	let b = $state('b');
	let s = $state(1);
	let v = $state('x');
	let fails = true;
	let reset;

	function check() {
		if (fails) throw new Error('x');
		return 'ok';
	}

	export function all(node) {
		slide(node);
		const root = mount(Empty, { target: node });
		unmount(root);
		unmount(root);
		fails = false;
		reset();
		reset();
	}
</script>

<div>{@render text()}</div>
<div>{@render two()}</div>
<div>{@render one()}</div>
<svelte:element this={br}>x</svelte:element>
<svelte:element this={br}></svelte:element>
<svelte:element this={b}>x</svelte:element>
<button onclick={(s = undefined)}>{s}</button>
<select multiple bind:value={v}><option>x</option></select>
<svelte:boundary onerror={(e, r) => (reset = r)}><p>{check()}</p></svelte:boundary>
