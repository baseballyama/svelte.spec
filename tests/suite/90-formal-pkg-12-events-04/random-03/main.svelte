<script>
	import { log, fire, c0, setC0 } from './lib.js';

	let s0 = $state(undefined);
	let s1 = $state(undefined);
	let s2 = $state(1);
	let s3 = $state(0);
	let d0 = $derived(s3 ? s0 : s1);
	let d1 = $derived(log('d1', s3));
	s0 = 7;
	s1 = null;
	setC0(7);

	export const steps = {
		"(s0 = undefined)": () => (s0 = undefined),
		"(s1 = function () { return (log('v4', undefined), s3++); })": () => (s1 = function () { return (log('v4', undefined), s3++); }),
		"(s2 = 10)": () => (s2 = 10),
		"fire(1, 'ping')": () => fire(1, 'ping'),
		"(s0 = function () { return log('v5', s2); })": () => (s0 = function () { return log('v5', s2); }),
		"(s1 = function () { return log('v6', undefined); })": () => (s1 = function () { return log('v6', undefined); }),
		"(s2 = 11)": () => (s2 = 11),
		"fire(4, 'click')": () => fire(4, 'click'),
		"(s1 = function () { return (log('v7', undefined), (s2 = 1)); })": () => (s1 = function () { return (log('v7', undefined), (s2 = 1)); }),
		"(s2 = 12)": () => (s2 = 12),
		"setC0('text')": () => setC0('text'),
		"fire(3, 'click')": () => fire(3, 'click'),
		"(s0 = () => log('v8', $effect.tracking()))": () => (s0 = () => log('v8', $effect.tracking())),
		"(s1 = 'text')": () => (s1 = 'text'),
		"(s2 = 13)": () => (s2 = 13),
		"(s1 = () => ((log('v9', undefined), s3++)))": () => (s1 = () => ((log('v9', undefined), s3++))),
		"(s2 = 14)": () => (s2 = 14),
		"setC0(() => log('v10', s2))": () => setC0(() => log('v10', s2)),
		"fire(2, 'click')": () => fire(2, 'click'),
		"(s0 = () => log('v11', s2))": () => (s0 = () => log('v11', s2)),
		"(s1 = () => log('v12', d1))": () => (s1 = () => log('v12', d1)),
		"(s2 = 15)": () => (s2 = 15),
		"setC0(function () { return log('v13', s2); })": () => setC0(function () { return log('v13', s2); }),
		"fire(2, 'ping')": () => fire(2, 'ping'),
		"(s1 = () => log('v14', $effect.tracking()))": () => (s1 = () => log('v14', $effect.tracking())),
		"(s2 = 16)": () => (s2 = 16),
		"fire(1, 'click')": () => fire(1, 'click'),
		"(s0 = () => log('v15', s2))": () => (s0 = () => log('v15', s2)),
		"(s1 = 7)": () => (s1 = 7),
		"(s2 = 17)": () => (s2 = 17)
	};
</script>

<svelte:element this="div" data-n="0" onclick={log('v1', s1)} onping={[...[(s2 ? s0 : s1)]][0]} onpingcapture={log('v2', s2) ? s1 : 'text'}>
	<div data-n="1" onclick={c0} onping={[...[d0]][0]} onpingcapture={s1}>
		<div data-n="2" onclick={log('v3', s1)} onpingcapture={s3 ? d0 : null}></div>
	</div>
</svelte:element>
<div data-n="3" onclick={c0} onping={s0} onpingcapture={[...[(s3 ? d0 : null)]][0]}>
	<div data-n="4" onclick={[...[(s2 ? s0 : s1)]][0]} onping={s0}></div>
</div>
