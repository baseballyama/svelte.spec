<script>
	import { onDestroy } from 'svelte';
	const proto = window.EventTarget.prototype;
	const original = proto.addEventListener;
	proto.addEventListener = function (type, fn, options) {
		if (type === 'touchstart' || type === 'touchmove') console.log(type, options?.passive);
		return original.call(this, type, fn, options);
	};
	onDestroy(() => {
		proto.addEventListener = original;
	});
</script>

<div on:touchstart|nonpassive={(e) => { e.preventDefault(); console.log(e.defaultPrevented); }}></div>
<div on:touchmove={() => {}}></div>
