import { log } from './log.js';
const given = { a: 1 };
let o = $state(given), n = $state(1);
const say = (x) => { log('eval', x); return x; };
$inspect(say(n), o).with((say('callback'), (type, ...values) => { log(type, values, values[1] === given); }));
n++;
export const traced = (() => { $inspect.trace(say('label')); return n; })();
log(traced, o === given, (o.x = { b: 1 }) === o.x, await o.x.b);
