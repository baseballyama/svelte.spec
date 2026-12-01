<script>
	import { mount, unmount } from 'svelte';
	import Inner from './Inner.svelte';

	let button;
	function attachInner(node) {
		const root = node.attachShadow({ mode: 'closed' });
		const app = mount(Inner, { target: root });
		button = root.querySelector('button');
		return () => unmount(app);
	}
	export function getButton() {
		return button;
	}
</script>

<section onclick={() => console.log('outer')}>
	<div onclick={() => console.log('host')} {@attach attachInner}></div>
</section>
