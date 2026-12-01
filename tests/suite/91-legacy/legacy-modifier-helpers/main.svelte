<script>
	import { preventDefault, stopPropagation, once, self, trusted, stopImmediatePropagation } from 'svelte/legacy';
	const log = (label) => (e) => console.log(label, e.defaultPrevented);
</script>

<div onclick={() => console.log('outer')} role="presentation">
	<a href="#x" onclick={stopPropagation(preventDefault(log('pd')))}>a</a>
	<b onclick={once(log('once'))}>b</b>
	<i onclick={self(log('self'))} role="presentation"><span>i</span></i>
	<u onclick={trusted(log('trusted'))}>u</u>
	<s onclick={stopImmediatePropagation(log('sip'))}>s</s>
</div>
