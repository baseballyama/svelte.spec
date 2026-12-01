<script>
	import { onDestroy } from 'svelte';
	const proto = window.EventTarget.prototype;
	const original = proto.addEventListener;
	proto.addEventListener = function (type, fn, options) {
		// only the listeners on the elements of this component (the runtime may also add delegated
		// root listeners for touch events that earlier components registered)
		if ((type === 'touchstart' || type === 'touchmove') && this.nodeName === 'DIV') console.log(type, options?.passive);
		return original.call(this, type, fn, options);
	};
	onDestroy(() => {
		proto.addEventListener = original;
	});
</script>

<div on:touchstart|nonpassive={(e) => { e.preventDefault(); console.log(e.defaultPrevented); }}></div>
<div on:touchmove={() => {}}></div>
