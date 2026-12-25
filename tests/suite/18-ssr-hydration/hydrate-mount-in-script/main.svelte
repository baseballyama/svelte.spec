<script>
	import { mount } from 'svelte';
	import Plain from './Plain.svelte';

	// null while the component is rendered on the server
	const b = document.querySelector('b');
	if (b) {
		b.setAttribute('data-server', 'yes');
		mount(Plain, { target: document.createElement('div') });
	}
</script>

<b>after</b>
