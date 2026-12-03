<script>
	import { handlers } from 'svelte/legacy';
	const f1 = (e) => {
		console.log('f1');
		e.stopImmediatePropagation();
	};
	const f2 = (e) => {
		console.log('f2');
	};
	const handler = handlers(undefined, f1, f2);
</script>

<div onclick={() => console.log('parent')} role="presentation"><button onclick={handler}>x</button></div>
