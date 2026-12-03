<script>
	import { handlers } from 'svelte/legacy';
	const f0 = (e) => {
		console.log('f0');
	};
	const f1 = (e) => {
		console.log('f1');
	};
	const handler = handlers(f0, f1, undefined);
</script>

<div onclick={() => console.log('parent')} role="presentation"><button onclick={handler}>x</button></div>
