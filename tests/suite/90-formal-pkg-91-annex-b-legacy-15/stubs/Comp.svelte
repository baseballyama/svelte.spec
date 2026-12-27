<svelte:options runes />

<script>
	import { handlers, createBubbler, preventDefault, stopPropagation, stopImmediatePropagation, self, trusted, once, passive, nonpassive, run } from 'svelte/legacy';
	import { fail, t, text } from './h.js';
	import { record } from './calls.js';

	let { done } = $props();
	const bubble = createBubbler();
	done(record([
		() => handlers(),
		() => handlers(() => fail('called')),
		() => handlers(() => t('called', 'value'), () => fail('called')),
		() => handlers(undefined),
		() => handlers('click', () => t('called', 'value')),
		() => handlers(['click'], () => fail('called'), true),
		() => createBubbler(),
		() => createBubbler(() => fail('called')),
		() => createBubbler(() => t('called', 'value'), () => fail('called')),
		() => createBubbler(undefined),
		() => createBubbler('click', () => t('called', 'value')),
		() => createBubbler(['click'], () => fail('called'), true),
		() => preventDefault(),
		() => preventDefault(() => fail('called')),
		() => preventDefault(() => t('called', 'value'), () => fail('called')),
		() => preventDefault(undefined),
		() => preventDefault('click', () => t('called', 'value')),
		() => preventDefault(['click'], () => fail('called'), true),
		() => stopPropagation(),
		() => stopPropagation(() => fail('called')),
		() => stopPropagation(() => t('called', 'value'), () => fail('called')),
		() => stopPropagation(undefined),
		() => stopPropagation('click', () => t('called', 'value')),
		() => stopPropagation(['click'], () => fail('called'), true),
		() => stopImmediatePropagation(),
		() => stopImmediatePropagation(() => fail('called')),
		() => stopImmediatePropagation(() => t('called', 'value'), () => fail('called')),
		() => stopImmediatePropagation(undefined),
		() => stopImmediatePropagation('click', () => t('called', 'value')),
		() => stopImmediatePropagation(['click'], () => fail('called'), true),
		() => self(),
		() => self(() => fail('called')),
		() => self(() => t('called', 'value'), () => fail('called')),
		() => self(undefined),
		() => self('click', () => t('called', 'value')),
		() => self(['click'], () => fail('called'), true),
		() => trusted(),
		() => trusted(() => fail('called')),
		() => trusted(() => t('called', 'value'), () => fail('called')),
		() => trusted(undefined),
		() => trusted('click', () => t('called', 'value')),
		() => trusted(['click'], () => fail('called'), true),
		() => once(),
		() => once(() => fail('called')),
		() => once(() => t('called', 'value'), () => fail('called')),
		() => once(undefined),
		() => once('click', () => t('called', 'value')),
		() => once(['click'], () => fail('called'), true),
		() => passive(),
		() => passive(() => fail('called')),
		() => passive(() => t('called', 'value'), () => fail('called')),
		() => passive(undefined),
		() => passive('click', () => t('called', 'value')),
		() => passive(['click'], () => fail('called'), true),
		() => nonpassive(),
		() => nonpassive(() => fail('called')),
		() => nonpassive(() => t('called', 'value'), () => fail('called')),
		() => nonpassive(undefined),
		() => nonpassive('click', () => t('called', 'value')),
		() => nonpassive(['click'], () => fail('called'), true),
		() => run(() => t('called', 'value')),
		() => run(() => fail('called'))
	]));
</script>

<button onclick={handlers(bubble, () => fail('called'))} title={text(once(() => fail('called')))}>{text(preventDefault(fail))}</button>
