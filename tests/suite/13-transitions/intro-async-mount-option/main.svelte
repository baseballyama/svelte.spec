<script>
	import { mount } from 'svelte';
	import ScriptAwait from './ScriptAwait.svelte';
	import TemplateAwait from './TemplateAwait.svelte';
	import BoundaryAwait from './BoundaryAwait.svelte';

	/** @type {HTMLElement} */
	let off;
	/** @type {HTMLElement} */
	let on;

	/**
	 * @param {HTMLElement} target
	 * @param {boolean} intro
	 */
	function go(target, intro) {
		for (const component of [ScriptAwait, TemplateAwait, BoundaryAwait]) {
			const section = document.createElement('section');
			target.append(section);
			mount(component, { target: section, intro });
		}
	}
</script>

<div class="off" bind:this={off}></div>
<div class="on" bind:this={on}></div>
<button onclick={() => go(off, false)}>false</button>
<button onclick={() => go(on, true)}>true</button>
