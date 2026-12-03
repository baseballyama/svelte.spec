<script>
	import { handlers } from 'svelte/legacy';
	const f1 = (e) => {
		console.log('f1');
	};
	const f2 = (e) => {
		console.log('f2');
	};
	const f3 = (e) => {
		console.log('f3');
	};
	const f4 = (e) => {
		console.log('f4');
	};
	const handler = handlers(undefined, f1, f2, f3, f4);
</script>

<div onclick={() => console.log('parent')} role="presentation"><button onclick={handler}>x</button></div>
