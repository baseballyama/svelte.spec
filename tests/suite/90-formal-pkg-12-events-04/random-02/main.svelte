<script>
	import { log, fire, c0, setC0 } from './lib.js';

	let s0 = $state(undefined);
	let s1 = $state(undefined);
	let s2 = $state(1);
	let s3 = $state(0);
	let d0 = $derived(s3 ? s0 : s1);
	let d1 = $derived(log('d1', s3));
	s0 = () => ((log('v11', undefined), s3++));
	s1 = function () { return log('v12', d1); };
	setC0(undefined);

	export const steps = {
		"(s0 = function () { return (log('v4', undefined), (s2 = 0)); })": () => (s0 = function () { return (log('v4', undefined), (s2 = 0)); }),
		"(s1 = () => log('v5', d1))": () => (s1 = () => log('v5', d1)),
		"(s2 = 10)": () => (s2 = 10),
		"setC0(undefined)": () => setC0(undefined),
		"fire(3, 'click')": () => fire(3, 'click'),
		"(s0 = function () { return (log('v6', undefined), (s2 = 2)); })": () => (s0 = function () { return (log('v6', undefined), (s2 = 2)); }),
		"(s1 = () => log('v7', d1))": () => (s1 = () => log('v7', d1)),
		"(s2 = 11)": () => (s2 = 11),
		"fire(2, 'click')": () => fire(2, 'click'),
		"(s0 = undefined)": () => (s0 = undefined),
		"(s1 = null)": () => (s1 = null),
		"(s2 = 12)": () => (s2 = 12),
		"fire(1, 'click')": () => fire(1, 'click'),
		"(s0 = null)": () => (s0 = null),
		"(s2 = 13)": () => (s2 = 13),
		"fire(3, 'ping')": () => fire(3, 'ping'),
		"(s1 = 'text')": () => (s1 = 'text'),
		"(s2 = 14)": () => (s2 = 14),
		"(s0 = function () { return log('v8', s2); })": () => (s0 = function () { return log('v8', s2); }),
		"(s2 = 15)": () => (s2 = 15),
		"setC0(null)": () => setC0(null),
		"fire(1, 'ping')": () => fire(1, 'ping'),
		"(s0 = 7)": () => (s0 = 7),
		"(s1 = 7)": () => (s1 = 7),
		"(s2 = 16)": () => (s2 = 16),
		"setC0(() => log('v9', s2))": () => setC0(() => log('v9', s2)),
		"(s2 = 17)": () => (s2 = 17),
		"setC0(function () { return log('v10', d1); })": () => setC0(function () { return log('v10', d1); })
	};
</script>

<div data-n="0" {...{}}>
	<svelte:element this="div" data-n="1" onping={c0} onpingcapture={log('v1', s2) ? d0 : 'text'}></svelte:element>
</div>
<div data-n="2" onclick={log('v2', s2) ? (s2 ? s0 : s1) : (s3 ? d0 : null)} onping={() => log('v3', d1)}>
	<div data-n="3" onping={s0} onpingcapture={s0}></div>
</div>
