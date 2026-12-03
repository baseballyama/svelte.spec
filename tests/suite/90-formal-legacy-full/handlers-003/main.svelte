<script>
	import { handlers } from 'svelte/legacy';
	const f0 = (e) => {
		console.log('f0');
	};
	const handler = handlers(f0, null);
</script>

<div onclick={() => console.log('parent')} role="presentation"><button onclick={handler}>x</button></div>
