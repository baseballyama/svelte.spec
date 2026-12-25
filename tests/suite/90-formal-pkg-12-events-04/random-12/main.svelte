<script>
	import { log, fire, c0, setC0 } from './lib.js';

	let s0 = $state(undefined);
	let s1 = $state(undefined);
	let s2 = $state(1);
	let s3 = $state(0);
	let d0 = $derived(s3 ? s0 : s1);
	let d1 = $derived(log('d1', s3));
	s0 = undefined;
	s1 = () => log('v11', undefined);
	setC0(function () { return (log('v12', undefined), (s2 = 2)); });

	export const steps = {
		"(s0 = 7)": () => (s0 = 7),
		"(s1 = () => log('v3', d1))": () => (s1 = () => log('v3', d1)),
		"(s2 = 10)": () => (s2 = 10),
		"setC0(() => ((log('v4', undefined), (s2 = 0))))": () => setC0(() => ((log('v4', undefined), (s2 = 0)))),
		"fire(2, 'ping')": () => fire(2, 'ping'),
		"(s0 = function () { return log('v5', undefined); })": () => (s0 = function () { return log('v5', undefined); }),
		"(s1 = undefined)": () => (s1 = undefined),
		"(s2 = 11)": () => (s2 = 11),
		"fire(0, 'ping')": () => fire(0, 'ping'),
		"(s2 = 12)": () => (s2 = 12),
		"setC0(undefined)": () => setC0(undefined),
		"(s0 = 'text')": () => (s0 = 'text'),
		"(s1 = null)": () => (s1 = null),
		"(s2 = 13)": () => (s2 = 13),
		"setC0('text')": () => setC0('text'),
		"fire(0, 'click')": () => fire(0, 'click'),
		"(s0 = null)": () => (s0 = null),
		"(s1 = function () { return log('v6', undefined); })": () => (s1 = function () { return log('v6', undefined); }),
		"(s2 = 14)": () => (s2 = 14),
		"(s1 = () => ((log('v7', undefined), (s2 = 1))))": () => (s1 = () => ((log('v7', undefined), (s2 = 1)))),
		"(s2 = 15)": () => (s2 = 15),
		"fire(1, 'click')": () => fire(1, 'click'),
		"(s0 = function () { return (log('v8', undefined), s3++); })": () => (s0 = function () { return (log('v8', undefined), s3++); }),
		"(s2 = 16)": () => (s2 = 16),
		"setC0(() => ((log('v9', undefined), (s2 = 0))))": () => setC0(() => ((log('v9', undefined), (s2 = 0)))),
		"(s0 = () => ((log('v10', undefined), s3++)))": () => (s0 = () => ((log('v10', undefined), s3++))),
		"(s1 = 'text')": () => (s1 = 'text'),
		"(s2 = 17)": () => (s2 = 17)
	};
</script>

<div data-n="0" onclick={[...[d0]][0]} onping={log('v1', d0)}></div>
<div data-n="1" onping={s1} onpingcapture={s3 ? d0 : null}>
	<div data-n="2" onping={log('v2', s2) ? d0 : c0} onpingcapture={s0}></div>
</div>
