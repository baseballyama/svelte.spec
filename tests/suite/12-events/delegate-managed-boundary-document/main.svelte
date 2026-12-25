<script>
	import { on } from 'svelte/events';

	/** @type {HTMLElement} */
	let section;

	$effect(() => {
		const cleanups = [
			on(section, 'click', () => console.log('section')),
			on(document, 'click', () => console.log('document')),
			on(window, 'click', () => console.log('window'))
		];
		return () => cleanups.forEach((cleanup) => cleanup());
	});

	/** Moves the element to the body, out of the mount target. */
	function portal(node) {
		document.body.appendChild(node);
		return { destroy: () => node.remove() };
	}
</script>

<div class="outer" use:portal onclick={() => console.log('outer')}>
	<section bind:this={section}>
		<button onclick={() => console.log('button')}>x</button>
	</section>
	<button onclick={() => console.log('other button')}>y</button>
</div>
