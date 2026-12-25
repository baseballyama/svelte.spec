<script>
	import { log, fire, c0, setC0 } from './lib.js';

	let s0 = $state(undefined);
	let s1 = $state(undefined);
	let s2 = $state(1);
	let s3 = $state(0);
	let d0 = $derived(s3 ? s0 : s1);
	let d1 = $derived(log('d1', s3));
	s0 = 'text';
	s1 = function () { return log('v14', undefined); };
	setC0(() => log('v15', $effect.tracking()));

	export const steps = {
		"(s0 = undefined)": () => (s0 = undefined),
		"(s1 = () => ((log('v3', undefined), (s2 = 1))))": () => (s1 = () => ((log('v3', undefined), (s2 = 1)))),
		"(s2 = 10)": () => (s2 = 10),
		"fire(3, 'ping')": () => fire(3, 'ping'),
		"(s0 = function () { return (log('v4', undefined), s3++); })": () => (s0 = function () { return (log('v4', undefined), s3++); }),
		"(s1 = 'text')": () => (s1 = 'text'),
		"(s2 = 11)": () => (s2 = 11),
		"fire(1, 'ping')": () => fire(1, 'ping'),
		"(s0 = null)": () => (s0 = null),
		"(s1 = () => log('v5', undefined))": () => (s1 = () => log('v5', undefined)),
		"(s2 = 12)": () => (s2 = 12),
		"fire(1, 'click')": () => fire(1, 'click'),
		"(s0 = 7)": () => (s0 = 7),
		"(s1 = undefined)": () => (s1 = undefined),
		"(s2 = 13)": () => (s2 = 13),
		"setC0(() => log('v6', s2))": () => setC0(() => log('v6', s2)),
		"fire(0, 'ping')": () => fire(0, 'ping'),
		"(s1 = () => log('v7', d1))": () => (s1 = () => log('v7', d1)),
		"(s2 = 14)": () => (s2 = 14),
		"setC0(() => log('v8', s2))": () => setC0(() => log('v8', s2)),
		"fire(4, 'ping')": () => fire(4, 'ping'),
		"(s0 = () => ((log('v9', undefined), (s2 = 0))))": () => (s0 = () => ((log('v9', undefined), (s2 = 0)))),
		"(s1 = function () { return (log('v10', undefined), s3++); })": () => (s1 = function () { return (log('v10', undefined), s3++); }),
		"(s2 = 15)": () => (s2 = 15),
		"setC0(() => ((log('v11', undefined), (s2 = 1))))": () => setC0(() => ((log('v11', undefined), (s2 = 1)))),
		"fire(0, 'click')": () => fire(0, 'click'),
		"(s0 = () => ((log('v12', undefined), s3++)))": () => (s0 = () => ((log('v12', undefined), s3++))),
		"(s1 = null)": () => (s1 = null),
		"(s2 = 16)": () => (s2 = 16),
		"(s0 = () => log('v13', d1))": () => (s0 = () => log('v13', d1)),
		"(s2 = 17)": () => (s2 = 17)
	};
</script>

<div data-n="0" {...{}} onclick={() => ((log('v1', undefined), s3++))} onping={s3 ? d0 : null} onpingcapture={log('v2', (s2 ? s0 : s1))}>
	<div data-n="1" onclick={c0} onping={[...[s0]][0]} onpingcapture={c0}>
		<svelte:element this="div" data-n="2" onclick={s3 ? d0 : null} onping={s3 ? d0 : null} onpingcapture={d0}></svelte:element>
	</div>
</div>
<div data-n="3" onping={s1} onpingcapture={[...[(s3 ? d0 : null)]][0]}>
	<svelte:element this="div" data-n="4" onclick={s1}></svelte:element>
</div>
