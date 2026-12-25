<script>
	import { mount, unmount } from 'svelte';
	import Inner from './Inner.svelte';
	function attach(node) {
		const root = node.attachShadow({ mode: 'open' });
		const p = document.createElement('p');
		p.innerHTML = '<slot></slot>';
		root.append(p);
		const app = mount(Inner, { target: root });
		return () => unmount(app);
	}
</script>

<section onclick={() => console.log('outer')}>
	<div onclick={() => console.log('host')} {@attach attach}><b onclick={() => console.log('slotted')}>b</b></div>
</section>
