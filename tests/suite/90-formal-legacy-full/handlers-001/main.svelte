<script>
	import { handlers } from 'svelte/legacy';
	const f0 = (e) => {
		console.log('f0');
	};
	const f2 = (e) => {
		console.log('f2');
	};
	const f4 = (e) => {
		console.log('f4');
	};
	const handler = handlers(f0, undefined, f2, undefined, f4);
</script>

<div onclick={() => console.log('parent')} role="presentation"><button onclick={handler}>x</button></div>
