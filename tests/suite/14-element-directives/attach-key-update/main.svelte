<script>
	import { createAttachmentKey } from 'svelte/attachments';
	const keep = createAttachmentKey();
	const swap = createAttachmentKey();
	function make(label) {
		return (node) => {
			console.log('attach ' + label);
			return () => console.log('cleanup ' + label);
		};
	}
	const stable = make('stable');
	const first = make('first');
	const second = make('second');
	let step = $state(0);
	let props = $derived(
		step === 0
			? { title: 't0', [keep]: stable, [swap]: first }
			: step === 1
				? { title: 't1', [keep]: stable, [swap]: second }
				: step === 2
					? { title: 't2', [keep]: stable, [swap]: false }
					: { title: 't3' }
	);
</script>

<button onclick={() => step++}>next</button>
<div {...props}></div>
