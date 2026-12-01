<script>
	import { onDestroy } from 'svelte';
	import { passive, nonpassive } from 'svelte/legacy';
	const proto = window.EventTarget.prototype;
	const original = proto.addEventListener;
	proto.addEventListener = function (type, fn, options) {
		if ((type === 'touchstart' || type === 'touchmove') && this.nodeName === 'DIV') console.log('add', type, options?.passive);
		return original.call(this, type, fn, options);
	};
	onDestroy(() => {
		proto.addEventListener = original;
	});
	const h = (e) => {
		e.preventDefault();
		console.log(e.type, e.defaultPrevented);
	};
</script>

<div use:passive={['touchstart', () => h]} use:nonpassive={['touchmove', () => h]}></div>
