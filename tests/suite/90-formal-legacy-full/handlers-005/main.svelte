<script>
	import { handlers } from 'svelte/legacy';
	const f0 = (e) => {
		console.log('f0');
		e.stopImmediatePropagation();
	};
	const f1 = (e) => {
		console.log('f1');
	};
	const f3 = (e) => {
		console.log('f3');
	};
	const handler = handlers(f0, f1, null, f3);
</script>

<div onclick={() => console.log('parent')} role="presentation"><button onclick={handler}>x</button></div>
